<script>
	import { onMount, flushSync } from 'svelte';
	import { asClassComponent } from 'svelte/legacy';
	import Child from './Child.svelte';
	let container;
	onMount(() => {
		const Ctor = asClassComponent(Child);
		const c = new Ctor({ target: container, props: { a: 1 } });
		c.$on('x', (e) => console.log('first', e.detail));
		c.$on('x', (e) => console.log('second', e.detail));
		c.$set({ b: 2 });
		console.log(container.textContent);
		flushSync();
		console.log(container.textContent);
		container.querySelector('button').click();
		c.$destroy();
	});
</script>

<div bind:this={container}></div>
