<script>
	import { b } from './dep.js';
</script>

{#each ['item'] as b}
	<i>{b}</i>
	{#snippet row(b)}
		<i>{b}</i>
		{#await 'value' then b}
			<i>{b}</i>
			<i>{['param'].map((b) => b)[0]}</i>
		{/await}
	{/snippet}
	{@render row('argument')}
	<i>{b}</i>
{/each}
<i>{b}</i>
