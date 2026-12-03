<script>
	import { installInert } from './inert.js';
	import { cubicInOut, cubicOut, linear, quadIn } from 'svelte/easing';


	installInert();

	let v0 = $state(false);
	let v1 = $state(false);
	let v2 = $state(false);
	let v3 = $state(false);

	/** @param {Element} node @param {string} what */
	const log = (node, what) => console.log(`${node.id}@${performance.now()}:${what}`);
	/** @param {number} t */
	const r = (t) => Math.round(t * 10000) / 10000;

	/** @param {Element} node */
	function t0(node) {
		log(node, 'call');
		return { delay: 30, duration: 100, easing: cubicInOut, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t1(node) {
		log(node, 'call');
		return { delay: 0, duration: 100, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t2(node) {
		log(node, 'call');
		return { delay: 30, duration: 80, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t3(node) {
		log(node, 'call');
		return { delay: 30, duration: 240, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t4(node) {
		log(node, 'call');
		return { delay: 0, duration: 150, easing: cubicOut, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t5(node) {
		log(node, 'call');
		return { delay: 0, duration: 80, easing: quadIn };
	}

	/** @param {Element} node */
	function t6(node) {
		log(node, 'call');
		return { delay: 50, duration: 200, easing: cubicInOut, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}
</script>

<button onclick={() => (v0 = !v0)}>v0</button>
<button onclick={() => (v1 = !v1)}>v1</button>
<button onclick={() => (v2 = !v2)}>v2</button>
<button onclick={() => (v3 = !v3)}>v3</button>

<output>
	<p id="e7" in:t5 out:t6 onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>7</p>
	{#if v0}
		<div id="e3" transition:t1|global onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>
			{#if v1}
				<p id="e1">1</p>
				{#if v2}
					<p id="e2" out:t0|global onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>2</p>
				{/if}
			{/if}
		</div>
		<div id="e6" transition:t4|global onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>
			{#if v3}
				<p id="e4" out:t2 onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>4</p>
				<p id="e5" in:t3 onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>5</p>
			{/if}
		</div>
	{/if}
</output>
