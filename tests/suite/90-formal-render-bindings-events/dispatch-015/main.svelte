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
<svelte:document onclickcapture={H('dc', false)} />
<svelte:body onclick={H('b', false)} />
<section id="e0" onclick={H('e0', false)} onclickcapture={H('e0c', false)} {@attach native('e0nc0', false, true)} {@attach managed('e0m1', false)}>
	<nav id="e1" onclickcapture={H('e1c', false)}>
		<section id="e2" onclick={H('e2', true)} {@attach native('e2nc0', false, true)} {@attach native('e2nc1', false, true)}></section>
		<nav id="e3" onclickcapture={H('e3c', true)} {@attach native('e3nc0', true, true)} {@attach native('e3nc1', false, true)}></nav>
	</nav>
	<nav id="e4" onclick={H('e4', false)}></nav>
</section>
