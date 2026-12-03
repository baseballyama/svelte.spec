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

<svelte:window onclick={H('w', false)} onclickcapture={H('wc', false)} />
<svelte:document onclickcapture={H('dc', false)} />
<nav id="e0" {@attach managed('e0m0', false)}>
	<article id="e1" {@attach native('e1n0', false, false)} {@attach native('e1nc1', false, true)}>
		<nav id="e2" onclick={H('e2', true)} onclickcapture={H('e2c', false)}>
			<article id="e3" onclick={H('e3', false)} onclickcapture={H('e3c', false)}></article>
			<section id="e4" onclick={H('e4', false)}></section>
		</nav>
		<article id="e5" onclick={H('e5', false)}>
			<article id="e6" onclick={H('e6', true)} {@attach native('e6nc0', false, true)}></article>
		</article>
	</article>
	<section id="e7" {@attach managed('e7m0', true)} {@attach native('e7n1', false, false)}>
		<article id="e8" onclick={H('e8', true)}>
			<div id="e9" onclickcapture={H('e9c', false)}></div>
		</article>
		<nav id="e10" onclick={H('e10', false)} onclickcapture={H('e10c', false)}>
			<article id="e11" onclickcapture={H('e11c', false)} {@attach native('e11nc0', false, true)} {@attach native('e11n1', true, false)}></article>
		</nav>
	</section>
</nav>
