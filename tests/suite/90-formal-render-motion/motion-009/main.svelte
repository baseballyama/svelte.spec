<script>
	import { installInert } from './inert.js';
	import { cubicOut, linear, quadIn } from 'svelte/easing';


	installInert();

	let v0 = $state(false);
	let v1 = $state(false);
	let v2 = $state(false);
	let v3 = $state(false);
	let v4 = $state(false);

	/** @param {Element} node @param {string} what */
	const log = (node, what) => console.log(`${node.id}@${performance.now()}:${what}`);
	/** @param {number} t */
	const r = (t) => Math.round(t * 10000) / 10000;

	/** @param {Element} node */
	function t0(node) {
		log(node, 'call');
		return { delay: 30, duration: 240, easing: linear, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t1(node) {
		log(node, 'call');
		return { delay: 30, duration: 120, easing: quadIn, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t2(node) {
		log(node, 'call');
		return { delay: 0, duration: 200, easing: quadIn, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t3(node) {
		log(node, 'call');
		return { delay: 30, duration: 100, easing: quadIn, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t4(node) {
		log(node, 'call');
		return { delay: 0, duration: 150, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t5(node) {
		log(node, 'call');
		return { delay: 50, duration: 120, easing: quadIn, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t6(node) {
		log(node, 'call');
		return { delay: 0, duration: 120, easing: cubicOut, css: (t) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (v0 = !v0)}>v0</button>
<button onclick={() => (v1 = !v1)}>v1</button>
<button onclick={() => (v2 = !v2)}>v2</button>
<button onclick={() => (v3 = !v3)}>v3</button>
<button onclick={() => (v4 = !v4)}>v4</button>

<output>
	{#if v0}
		<p id="e1" out:t0 onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>1</p>
		<p id="e2" in:t1 onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>2</p>
		{#if v1}
			<p id="e3" out:t2 onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>3</p>
			{#if v2}
				<p id="e4" transition:t3|global onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>4</p>
			{/if}
		{/if}
	{/if}
	{#if v3}
		<p id="e5" transition:t4|global onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>5</p>
		{#if v4}
			<p id="e6" transition:t5|global onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>6</p>
			<p id="e7" out:t6 onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>7</p>
		{/if}
	{/if}
</output>
