<script>
	import { onMount } from 'svelte';
	import { asClassComponent } from 'svelte/legacy';
	import Child from './Child.svelte';
	let container;
	onMount(() => {
		const Ctor = asClassComponent(Child);
		const c = new Ctor({ target: container });
		for (const type of ['x', 'click']) {
			let added = false;
			c.$on(type, () => {
				console.log(type, 'first');
				if (!added) {
					added = true;
					c.$on(type, () => console.log(type, 'added'));
				}
			});
		}
		const button = container.querySelector('button');
		const span = container.querySelector('span');
		button.click();
		console.log('--');
		button.click();
		console.log('--');
		span.click();
		console.log('--');
		span.click();
		c.$destroy();
	});
</script>

<div bind:this={container}></div>
