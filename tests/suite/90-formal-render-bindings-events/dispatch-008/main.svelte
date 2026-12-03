<script>
	import { on } from 'svelte/events';
	// a handler logs its label and may stop propagation
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	// a native listener, added with addEventListener
	const native = (label, stop, capture) => (node) => {
		const f = H(label, stop);
		node.addEventListener('click', f, capture);
		return () => node.removeEventListener('click', f, capture);
	};
	// a managed listener, added with `on` (sec-addmanagedlistener)
	const managed = (label, stop) => (node) => on(node, 'click', H(label, stop));
</script>

<svelte:window onclick={H('w', false)} />
<svelte:document onclick={H('d', false)} />
<div id="e0" {@attach native('e0nc0', false, true)} {@attach native('e0n1', false, false)}>
	<section id="e1" {@attach native('e1nc0', true, true)}>
		<section id="e2" onclick={H('e2', false)}>
			<section id="e3" onclick={H('e3', false)} onclickcapture={H('e3c', false)}></section>
			<div id="e4" onclick={H('e4', false)} onclickcapture={H('e4c', false)} {@attach native('e4nc0', false, true)}></div>
		</section>
	</section>
</div>
<div id="e5" onclickcapture={H('e5c', false)}>
	<nav id="e6">
		<nav id="e7" onclick={H('e7', false)} {@attach managed('e7m0', true)} {@attach native('e7nc1', true, true)}></nav>
		<section id="e8" {@attach native('e8n0', false, false)} {@attach managed('e8m1', false)}>
			<div id="e9" onclick={H('e9', false)} onclickcapture={H('e9c', false)} {@attach managed('e9m0', true)} {@attach managed('e9m1', false)}></div>
		</section>
	</nav>
	<div id="e10" onclickcapture={H('e10c', true)}></div>
</div>
