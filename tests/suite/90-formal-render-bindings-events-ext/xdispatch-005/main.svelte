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

<svelte:document onclick={H('d', 'throw')} />
<svelte:body onclick={H('b', 'imm')} />
<div id="e0" onclick={H('e0', 'none')} {@attach managed('e0m0', 'none')} {@attach native('e0n1', 'throw', false)}>
	<section id="e1" {...{ onclick: H('e1', 'none') }} {@attach managed('e1m0', 'none')} {@attach native('e1n1', 'none', false)}>
		<div id="e2" {@attach native('e2nc0', 'stop', true)} {@attach managed('e2m1', 'none')}>
			<fieldset id="e3" disabled onclick={H('e3', 'none')} onclickcapture={H('e3c', 'imm')} {@attach native('e3n0', 'none', false)} {@attach native('e3nc1', 'none', true)}></fieldset>
			<section id="e4" {...{ onclick: H('e4', 'imm') }} {@attach native('e4nc0', 'none', true)} {@attach managed('e4m1', 'stop')}></section>
		</div>
		<div id="e5" {...{ onclick: H('e5', 'imm') }} {@attach native('e5n0', 'none', false)}>
			<div id="e6" {...{ onclick: H('e6', 'none') }}></div>
		</div>
	</section>
</div>
<article id="e7" {...{ onclick: H('e7', 'throw') }}>
	<fieldset id="e8" disabled onclick={H('e8', 'throw')} {@attach native('e8nc0', 'throw', true)} {@attach native('e8n1', 'none', false)}></fieldset>
</article>
