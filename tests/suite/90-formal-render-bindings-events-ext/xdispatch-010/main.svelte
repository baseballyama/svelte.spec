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
<svelte:body onclick={H('b', 'none')} />
<fieldset id="e0" {@attach managed('e0m0', 'none')} {@attach managed('e0m1', 'none')}>
	<article id="e1" onclick={H('e1', 'none')} {@attach native('e1nc0', 'none', true)} {@attach native('e1nc1', 'none', true)}>
		<fieldset id="e2" disabled {...{ onclick: H('e2', 'imm') }}>
			<nav id="e3" {...{ onclick: H('e3', 'none') }} {@attach native('e3n0', 'none', false)}></nav>
			<div id="e4" onclick={H('e4', 'none')} onclickcapture={H('e4c', 'none')}></div>
		</fieldset>
	</article>
</fieldset>
<nav id="e5" {@attach native('e5nc0', 'imm', true)} {@attach native('e5nc1', 'none', true)}>
	<section id="e6" onclick={H('e6', 'none')} {@attach native('e6n0', 'none', false)}>
		<article id="e7" onclick={H('e7', 'none')} onclickcapture={H('e7c', 'none')} {@attach native('e7nc0', 'none', true)} {@attach native('e7n1', 'throw', false)}>
			<nav id="e8" onclickcapture={H('e8c', 'stop')}></nav>
		</article>
		<article id="e9" {@attach native('e9n0', 'none', false)} {@attach native('e9n1', 'throw', false)}>
			<nav id="e10" {@attach native('e10n0', 'imm', false)}></nav>
			<section id="e11" onclickcapture={H('e11c', 'none')} {@attach native('e11nc0', 'none', true)}></section>
		</article>
	</section>
	<fieldset id="e12" disabled onclick={H('e12', 'throw')} {@attach managed('e12m0', 'none')}>
		<article id="e13" {...{ onclick: H('e13', 'imm') }} {@attach native('e13n0', 'imm', false)}>
			<fieldset id="e14" {...{ onclick: H('e14', 'throw') }} {@attach managed('e14m0', 'none')} {@attach native('e14n1', 'none', false)}></fieldset>
		</article>
		<nav id="e15" onclick={H('e15', 'stop')} onclickcapture={H('e15c', 'none')} {@attach native('e15n0', 'none', false)} {@attach native('e15nc1', 'throw', true)}>
			<article id="e16" onclick={H('e16', 'imm')} {@attach native('e16nc0', 'none', true)}></article>
		</nav>
	</fieldset>
</nav>
