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

<svelte:window onclickcapture={H('wc', 'stop')} />
<svelte:document onclickcapture={H('dc', 'none')} />
<nav id="e0" onclick={H('e0', 'throw')} {@attach native('e0nc0', 'none', true)}>
	<fieldset id="e1" onclick={H('e1', 'none')}>
		<article id="e2" onclick={H('e2', 'none')} onclickcapture={H('e2c', 'none')} {@attach native('e2nc0', 'none', true)}>
			<section id="e3" onclickcapture={H('e3c', 'none')} {@attach native('e3nc0', 'throw', true)}></section>
		</article>
		<div id="e4" onclick={H('e4', 'none')} {@attach native('e4nc0', 'none', true)}>
			<nav id="e5" onclick={H('e5', 'stop')}></nav>
			<article id="e6" onclick={H('e6', 'none')}></article>
		</div>
	</fieldset>
	<article id="e7" {...{ onclick: H('e7', 'none') }} onclickcapture={H('e7c', 'imm')} {@attach managed('e7m0', 'none')} {@attach native('e7n1', 'none', false)}></article>
</nav>
