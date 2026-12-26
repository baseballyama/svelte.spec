<script>
	let n = $state(0);
</script>

{#each ['x', 'y'] as each_item, index}
	{@const text = each_item + index}
	{@const button = text + n}
	{@const node = button + '/' + text}
	<button onclick={() => { console.log(node + text); n++; }}>{button}</button>
	<p>{text}{#if n}{@const consequent = 'c' + n}{@const p = 'p' + consequent}<i>{consequent}{p}{node}</i>{/if}</p>
{/each}
{#snippet fragment(root)}
	{let anchor = $state('anchor')}
	{const i = root + anchor}
	<i>{root}{anchor}{i}</i>
	<button onclick={() => (anchor += '!')}>{anchor}</button>
	{#if n === 0}{@render root_1('nested')}{/if}
{/snippet}
{#snippet root_1(node)}<u>{node}{n}</u>{/snippet}
{@render fragment('argument')}
{#await 'value' then event}<em>{event}{n}</em>{/await}
{#key n}{@const alternate = n + 'k'}<b>{alternate}</b>{/key}
