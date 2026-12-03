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
<fieldset id="e0" disabled onclick={H('e0', 'none')} {@attach managed('e0m0', 'none')} {@attach native('e0nc1', 'none', true)}>
	<fieldset id="e1" {@attach native('e1n0', 'none', false)} {@attach managed('e1m1', 'none')}>
		<nav id="e2" {...{ onclick: H('e2', 'stop') }} {@attach native('e2n0', 'none', false)} {@attach managed('e2m1', 'none')}>
			<div id="e3" onclick={H('e3', 'imm')} {@attach native('e3n0', 'none', false)} {@attach managed('e3m1', 'throw')}></div>
			<div id="e4" {@attach managed('e4m0', 'none')} {@attach managed('e4m1', 'none')}></div>
		</nav>
		<div id="e5" {...{ onclick: H('e5', 'throw') }} {@attach managed('e5m0', 'imm')} {@attach managed('e5m1', 'imm')}>
			<article id="e6" onclick={H('e6', 'none')}></article>
			<article id="e7" onclick={H('e7', 'throw')} onclickcapture={H('e7c', 'none')} {@attach managed('e7m0', 'stop')}></article>
		</div>
	</fieldset>
	<nav id="e8" {@attach native('e8nc0', 'none', true)} {@attach native('e8n1', 'none', false)}>
		<fieldset id="e9" {@attach managed('e9m0', 'stop')}>
			<article id="e10" {...{ onclick: H('e10', 'none') }} onclickcapture={H('e10c', 'imm')}></article>
		</fieldset>
	</nav>
</fieldset>
