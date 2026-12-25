<script>
	import { on } from 'svelte/events';

	/** @type {HTMLElement} */
	let section;

	$effect(() => {
		const stop = (event) => {
			console.log('native section');
			event.stopPropagation();
		};
		section.addEventListener('click', stop);
		const first = on(section, 'click', () => console.log('first'));
		const second = on(section, 'click', () => console.log('second'));
		return () => {
			section.removeEventListener('click', stop);
			first();
			second();
		};
	});
</script>

<section bind:this={section}>
	<div onclick={() => console.log('div')}>
		<button onclick={() => console.log('button')}>x</button>
		<button>y</button>
	</div>
</section>
