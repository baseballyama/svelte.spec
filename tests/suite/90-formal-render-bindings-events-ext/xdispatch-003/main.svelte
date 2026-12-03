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

<svelte:window onclick={H('w', 'none')} />
<nav id="e0" {...{ onclick: H('e0', 'none') }} {@attach native('e0n0', 'stop', false)}>
	<article id="e1" onclick={H('e1', 'none')} {@attach native('e1nc0', 'none', true)}>
		<fieldset id="e2" {...{ onclick: H('e2', 'imm') }} onclickcapture={H('e2c', 'throw')}></fieldset>
		<div id="e3" onclick={H('e3', 'none')} {@attach managed('e3m0', 'none')} {@attach native('e3n1', 'imm', false)}></div>
	</article>
</nav>
