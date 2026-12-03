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

<svelte:window onclick={H('w', 'imm')} />
<svelte:body onclick={H('b', 'none')} />
<fieldset id="e0" onclickcapture={H('e0c', 'throw')}>
	<fieldset id="e1" {@attach native('e1n0', 'none', false)} {@attach managed('e1m1', 'imm')}>
		<nav id="e2" onclick={H('e2', 'throw')} {@attach native('e2n0', 'none', false)}></nav>
		<section id="e3" onclick={H('e3', 'none')} {@attach native('e3n0', 'stop', false)}>
			<section id="e4" onclick={H('e4', 'none')} {@attach managed('e4m0', 'stop')} {@attach native('e4n1', 'imm', false)}></section>
		</section>
	</fieldset>
	<fieldset id="e5" onclick={H('e5', 'none')} {@attach native('e5nc0', 'none', true)}></fieldset>
</fieldset>
