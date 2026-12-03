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
<svelte:document onclick={H('d', 'none')} />
<nav id="e0" onclick={H('e0', 'none')} {@attach managed('e0m0', 'none')}>
	<section id="e1" onclick={H('e1', 'none')} {@attach native('e1n0', 'imm', false)}>
		<section id="e2" {@attach native('e2nc0', 'none', true)} {@attach native('e2nc1', 'none', true)}></section>
		<article id="e3" onclick={H('e3', 'throw')} {@attach managed('e3m0', 'stop')} {@attach native('e3nc1', 'imm', true)}>
			<fieldset id="e4" onclick={H('e4', 'imm')} {@attach native('e4nc0', 'none', true)}></fieldset>
			<fieldset id="e5" disabled></fieldset>
		</article>
	</section>
	<nav id="e6" onclick={H('e6', 'stop')}>
		<nav id="e7" onclick={H('e7', 'none')} onclickcapture={H('e7c', 'none')} {@attach managed('e7m0', 'imm')} {@attach managed('e7m1', 'none')}>
			<fieldset id="e8" {...{ onclick: H('e8', 'throw') }} {@attach native('e8n0', 'none', false)}></fieldset>
			<article id="e9"></article>
		</nav>
		<nav id="e10" {...{ onclick: H('e10', 'none') }} {@attach managed('e10m0', 'none')}></nav>
	</nav>
</nav>
