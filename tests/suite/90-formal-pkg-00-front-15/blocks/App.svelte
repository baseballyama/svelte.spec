<script>
	import { log, boom, ok, bad } from './helpers.js';

	let rows = $state([{ id: 1, tags: ['a', 'b'] }, { id: 2, tags: [] }, { id: 3 }]);
	let none = $state([]);
	let k = $state(3);
	const slow = ok(1);
	const rejected = bad('r');
</script>

{#if log('t', k > 5)}big{:else}{#if k === 3}<b>three</b>{:else}other{/if}{/if}{#if 0}zero{/if}<ul>{#each log('rows', rows) as { id, tags = ['-'] }, i (boom('key'))}<li title={id}>{i}:{#each tags as t}[{t}{k}]{:else}empty{/each}</li>{/each}</ul>{#each none as x}{x}{:else}<i>nothing</i>{/each}{#each null as x}{x}{:else}<i>null</i>{/each}{#each [7, 8], n}{n}{/each}{#each 'ab' as c}<s>{c}</s>{/each}{#key boom('never')}keyed{/key}{#await slow}pending{:then v}{v}{/await}{#await rejected}also pending{:then v}{v}{/await}{#await log('now', { p: 5 })}no{:then { p, q = p + 1 }}{p}{q}{/await}
