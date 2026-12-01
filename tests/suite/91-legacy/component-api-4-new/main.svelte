<script>
	import { onMount, flushSync } from 'svelte';
	import Child from './Child.svelte';
	let container;
	onMount(() => {
		const c = new Child({ target: container, props: { name: 'a' } });
		console.log(container.innerHTML.replace(/<!---->/g, ''));
		const off = c.$on('hello', (e) => console.log('hello', e.detail));
		container.querySelector('button').click();
		c.$set({ name: 'b' });
		console.log(container.innerHTML.replace(/<!---->/g, ''), c.name);
		flushSync();
		console.log(container.innerHTML.replace(/<!---->/g, ''), c.name);
		c.name = 'c';
		console.log(container.innerHTML.replace(/<!---->/g, ''));
		off();
		container.querySelector('button').click();
		c.$destroy();
		console.log(JSON.stringify(container.innerHTML.replace(/<!---->/g, '')));
	});
</script>

<div bind:this={container}></div>
