<script>
	import { onMount } from 'svelte';
	import { asClassComponent } from 'svelte/legacy';
	import Child from './Child.svelte';
	let container;
	onMount(() => {
		const Ctor = asClassComponent(Child);
		const c = new Ctor({ target: container, props: { n: 5 } });
		const off = c.$on('x', function (e) {
			console.log('x', e.detail, this === c);
		});
		container.querySelector('button').click();
		off();
		container.querySelector('button').click();
		c.$destroy();
	});
</script>

<div bind:this={container}></div>
