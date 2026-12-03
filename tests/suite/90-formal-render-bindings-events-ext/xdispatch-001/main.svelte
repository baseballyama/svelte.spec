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

<svelte:document onclick={H('d', 'none')} onclickcapture={H('dc', 'none')} />
<article id="e0" onclick={H('e0', 'none')} {@attach native('e0n0', 'imm', false)}>
	<div id="e1" onclick={H('e1', 'none')}>
		<section id="e2" {...{ onclick: H('e2', 'stop') }} {@attach managed('e2m0', 'none')} {@attach native('e2n1', 'none', false)}></section>
		<fieldset id="e3"></fieldset>
	</div>
	<article id="e4" {@attach native('e4n0', 'none', false)}></article>
</article>
<fieldset id="e5" disabled {...{ onclick: H('e5', 'throw') }}>
	<article id="e6">
		<fieldset id="e7" disabled></fieldset>
		<section id="e8" {...{ onclick: H('e8', 'none') }} {@attach managed('e8m0', 'none')} {@attach native('e8n1', 'throw', false)}></section>
	</article>
	<section id="e9">
		<div id="e10" {...{ onclick: H('e10', 'throw') }} {@attach native('e10n0', 'imm', false)}></div>
		<nav id="e11" {...{ onclick: H('e11', 'none') }} {@attach managed('e11m0', 'imm')} {@attach managed('e11m1', 'none')}>
			<article id="e12" {...{ onclick: H('e12', 'throw') }}></article>
			<div id="e13" onclick={H('e13', 'imm')}></div>
		</nav>
	</section>
</fieldset>
