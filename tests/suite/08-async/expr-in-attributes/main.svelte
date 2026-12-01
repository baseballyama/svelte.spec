<script>
	import Child from './Child.svelte';

	let n = $state(1);
	const get = (value) => Promise.resolve(value);
</script>

<button onclick={() => n++}>more</button>

<div
	id={await get(`id${n}`)}
	class:active={await get(n > 1)}
	style:color={await get(n > 1 ? 'red' : 'blue')}
	{...await get({ 'data-n': n })}
></div>

<Child value={await get(n * 10)} />

<svelte:element this={await get(n > 1 ? 'section' : 'article')}>{n}</svelte:element>
