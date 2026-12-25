<script>
	import { on } from 'svelte/events';

	/** @type {HTMLElement} */
	let active;
	/** @type {HTMLElement} */
	let passive;

	$effect(() => {
		const first = on(active, 'touchstart', () => {});
		const second = on(passive, 'touchstart', () => {}, { passive: true });
		return () => {
			first();
			second();
		};
	});

	const prevent = (event) => event.preventDefault();
</script>

<div bind:this={active}>
	<p ontouchstart={prevent}></p>
	<p {...{ ontouchstart: prevent }}></p>
</div>
<div bind:this={passive}>
	<p ontouchstart={prevent}></p>
</div>
<div>
	<p ontouchstart={prevent}></p>
</div>
