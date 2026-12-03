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

<svelte:document onclick={H('d', 'none')} />
<svelte:body onclick={H('b', 'throw')} />
<section id="e0" onclick={H('e0', 'stop')}>
	<div id="e1" {@attach native('e1n0', 'none', false)} {@attach managed('e1m1', 'none')}>
		<div id="e2" onclick={H('e2', 'none')} {@attach managed('e2m0', 'imm')} {@attach native('e2nc1', 'imm', true)}>
			<fieldset id="e3" disabled {@attach native('e3n0', 'none', false)} {@attach native('e3n1', 'none', false)}></fieldset>
		</div>
	</div>
</section>
