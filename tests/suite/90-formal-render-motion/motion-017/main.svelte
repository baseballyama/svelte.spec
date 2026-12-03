<script>
	import { installInert } from './inert.js';
	import { cubicOut, linear } from 'svelte/easing';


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
		return { delay: 0, duration: 150, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t1(node) {
		log(node, 'call');
		return { delay: 30, duration: 100, easing: linear, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t2(node) {
		log(node, 'call');
		return { delay: 0, duration: 0, easing: cubicOut, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t3(node) {
		log(node, 'call');
		return { delay: 30, duration: 100, easing: linear, css: (t) => `opacity: ${t}` };
	}

	/** @param {Element} node */
	function t4(node) {
		log(node, 'call');
		return { delay: 0, duration: 120, easing: cubicOut, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}
</script>

<button onclick={() => (v0 = !v0)}>v0</button>
<button onclick={() => (v1 = !v1)}>v1</button>
<button onclick={() => (v2 = !v2)}>v2</button>
<button onclick={() => (v3 = !v3)}>v3</button>

<output>
	<div id="e6" transition:t4|global onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>
		{#if v3}
			<p id="e5" in:t3|global onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>5</p>
		{/if}
	</div>
	{#if v0}
		<p id="e1" transition:t0 onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>1</p>
	{/if}
	{#if v1}
		<p id="e2" transition:t1|global onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>2</p>
		<p id="e3" transition:t2|global onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>3</p>
		{#if v2}
			<p id="e4">4</p>
		{/if}
	{/if}
</output>
