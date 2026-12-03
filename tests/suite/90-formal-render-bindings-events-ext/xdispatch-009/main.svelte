<script>
	import { on } from 'svelte/events';
	// a handler logs its label and event.currentTarget, and may stop propagation, stop
	// immediate propagation or throw an error whose code is its label
	const H = (label, act) => (e) => {
		console.log(label);
		(globalThis.__currentTargets ??= []).push(e.currentTarget);
		if (act === 'stop') e.stopPropagation();
		if (act === 'imm') e.stopImmediatePropagation();
		if (act === 'throw') throw Object.assign(new Error(label), { code: label });
	};
	// a native listener, added with addEventListener
	const native = (label, act, capture) => (node) => {
		const f = H(label, act);
		node.addEventListener('click', f, capture);
		return () => node.removeEventListener('click', f, capture);
	};
	// a managed listener, added with `on` (sec-addmanagedlistener)
	const managed = (label, act) => (node) => on(node, 'click', H(label, act));
</script>

<svelte:window onclickcapture={H('wc', 'throw')} />
<svelte:document onclickcapture={H('dc', 'stop')} />
<svelte:body onclick={H('b', 'throw')} />
<article id="e0" onclick={H('e0', 'none')} onclickcapture={H('e0c', 'none')}>
	<fieldset id="e1" onclick={H('e1', 'throw')} {@attach native('e1nc0', 'none', true)} {@attach managed('e1m1', 'none')}></fieldset>
</article>
<div id="e2" {...{ onclick: H('e2', 'stop') }} onclickcapture={H('e2c', 'imm')}>
	<fieldset id="e3" disabled onclick={H('e3', 'none')} {@attach native('e3nc0', 'throw', true)}>
		<article id="e4" onclick={H('e4', 'none')}>
			<nav id="e5" onclick={H('e5', 'stop')} {@attach native('e5n0', 'none', false)} {@attach native('e5n1', 'none', false)}></nav>
		</article>
		<div id="e6" onclickcapture={H('e6c', 'none')} {@attach managed('e6m0', 'none')}>
			<article id="e7" {...{ onclick: H('e7', 'imm') }} {@attach native('e7nc0', 'none', true)} {@attach native('e7n1', 'none', false)}></article>
		</div>
	</fieldset>
	<fieldset id="e8" disabled>
		<article id="e9" onclick={H('e9', 'stop')}></article>
		<article id="e10" onclick={H('e10', 'imm')} {@attach managed('e10m0', 'none')} {@attach managed('e10m1', 'none')}>
			<nav id="e11" {...{ onclick: H('e11', 'none') }} onclickcapture={H('e11c', 'stop')} {@attach native('e11nc0', 'throw', true)} {@attach native('e11n1', 'imm', false)}></nav>
			<div id="e12" onclick={H('e12', 'stop')}></div>
		</article>
	</fieldset>
</div>
