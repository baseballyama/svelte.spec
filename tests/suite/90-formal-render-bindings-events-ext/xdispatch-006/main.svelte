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

<svelte:window onclick={H('w', 'none')} onclickcapture={H('wc', 'none')} />
<svelte:document onclick={H('d', 'throw')} onclickcapture={H('dc', 'none')} />
<svelte:body onclick={H('b', 'none')} />
<fieldset id="e0" disabled onclickcapture={H('e0c', 'none')} {@attach native('e0n0', 'imm', false)}>
	<fieldset id="e1" disabled onclick={H('e1', 'throw')} onclickcapture={H('e1c', 'none')} {@attach native('e1n0', 'none', false)} {@attach native('e1nc1', 'imm', true)}>
		<fieldset id="e2" {...{ onclick: H('e2', 'none') }} onclickcapture={H('e2c', 'none')}></fieldset>
	</fieldset>
</fieldset>
