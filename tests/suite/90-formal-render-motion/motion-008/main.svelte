<script>
	import { installInert } from './inert.js';
	import { linear } from 'svelte/easing';


	installInert();

	let v0 = $state(false);
	let v1 = $state(false);
	let v2 = $state(false);

	/** @param {Element} node @param {string} what */
	const log = (node, what) => console.log(`${node.id}@${performance.now()}:${what}`);
	/** @param {number} t */
	const r = (t) => Math.round(t * 10000) / 10000;

	/** @param {Element} node */
	function t0(node) {
		log(node, 'call');
		return { delay: 0, duration: 240, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t1(node) {
		log(node, 'call');
		return { delay: 30, duration: 80, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t2(node) {
		log(node, 'call');
		return { delay: 0, duration: 80, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t3(node) {
		log(node, 'call');
		return { delay: 0, duration: 150, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t4(node) {
		log(node, 'call');
		return { delay: 0, duration: 100, easing: linear, tick: (t) => log(node, 'tick ' + r(t)) };
	}
</script>

<button onclick={() => (v0 = !v0)}>v0</button>
<button onclick={() => (v1 = !v1)}>v1</button>
<button onclick={() => (v2 = !v2)}>v2</button>

<output>
	<p id="e5" transition:t4 onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>5</p>
	{#if v0}
		<p id="e1" in:t0 onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>1</p>
		<div id="e4" in:t3 onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>
			{#if v1}
				<p id="e2" out:t1 onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>2</p>
				{#if v2}
					<p id="e3" transition:t2|global onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>3</p>
				{/if}
			{/if}
		</div>
	{/if}
</output>
