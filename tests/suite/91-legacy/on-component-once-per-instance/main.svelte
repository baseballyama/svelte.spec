<script>
	import Child from './Child.svelte';
</script>

{#each ['a', 'b'] as name}
	<Child {name} on:ping|once={(e) => console.log('each', e.detail)} />
{/each}
<Child name="c" on:ping|once={(e) => console.log('static', e.detail)} />
<Child name="d" on:ping|once={(e) => console.log('static', e.detail)} />
