<script>
	import { installInert } from './inert.js';
	import { linear } from 'svelte/easing';


	installInert();

	let v0 = $state(false);
	let v1 = $state(false);
	let v2 = $state(false);
	let v3 = $state(false);
	let v4 = $state(false);
	let v5 = $state(false);
	let v6 = $state(false);
	let v7 = $state(false);
	let v8 = $state(false);
	let v9 = $state(false);

	/** @param {Element} node @param {string} what */
	const log = (node, what) => console.log(`${node.id}@${performance.now()}:${what}`);
	/** @param {number} t */
	const r = (t) => Math.round(t * 10000) / 10000;

	/** @param {Element} node */
	function t0(node) {
		log(node, 'call');
		return { delay: 0, duration: 0, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t1(node) {
		log(node, 'call');
		return { delay: 20, duration: 150, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t2(node) {
		log(node, 'call');
		return { delay: 30, duration: 200, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t3(node) {
		log(node, 'call');
		return { delay: 0, duration: 120, easing: linear, css: (t) => `opacity: ${t}` };
	}

	/** @param {Element} node */
	function t4(node) {
		log(node, 'call');
		return { delay: 0, duration: 150, easing: linear, css: (t) => `opacity: ${t}` };
	}

	/** @param {Element} node */
	function t5(node) {
		log(node, 'call');
		return { delay: 30, duration: 100, easing: linear, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t6(node) {
		log(node, 'call');
		return { delay: 30, duration: 200, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t7(node) {
		log(node, 'call');
		return { delay: 30, duration: 60, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node, 'tick ' + r(t)) };
	}

	/** @param {Element} node */
	function t8(node) {
		log(node, 'call');
		return { delay: 0, duration: 240, easing: linear, css: (t) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (v0 = !v0)}>v0</button>
<button onclick={() => (v1 = !v1)}>v1</button>
<button onclick={() => (v2 = !v2)}>v2</button>
<button onclick={() => (v3 = !v3)}>v3</button>
<button onclick={() => (v4 = !v4)}>v4</button>
<button onclick={() => (v5 = !v5)}>v5</button>
<button onclick={() => (v6 = !v6)}>v6</button>
<button onclick={() => (v7 = !v7)}>v7</button>
<button onclick={() => (v8 = !v8)}>v8</button>
<button onclick={() => (v9 = !v9)}>v9</button>

<output>
	{#if v0}
		<p id="e1" transition:t0|global onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>1</p>
		<p id="e2">2</p>
		{#if v1}
			<p id="e3">3</p>
		{/if}
	{/if}
	{#if v2}
		<div id="e7" out:t3 onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>
			{#if v3}
				<div id="e5">
					{#if v4}
						<p id="e4" in:t1|global onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>4</p>
					{/if}
				</div>
				{#if v5}
					<p id="e6" transition:t2|global onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>6</p>
				{/if}
			{/if}
		</div>
		<div id="e12" in:t8|global onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>
			{#if v6}
				<p id="e8" transition:t4|global onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>8</p>
				<div id="e11" transition:t7 onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>
					{#if v7}
						<p id="e9" transition:t5 onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>9</p>
						<p id="e10" in:t6 onintrostart={(e) => log(e.currentTarget, 'introstart')} onintroend={(e) => log(e.currentTarget, 'introend')} onoutrostart={(e) => log(e.currentTarget, 'outrostart')} onoutroend={(e) => log(e.currentTarget, 'outroend')}>10</p>
					{/if}
				</div>
			{/if}
		</div>
		{#if v8}
			<p id="e13">13</p>
			{#if v9}
				<p id="e14">14</p>
				<p id="e15">15</p>
			{/if}
		{/if}
	{/if}
</output>
