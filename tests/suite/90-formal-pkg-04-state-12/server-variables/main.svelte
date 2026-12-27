<script>
	let count = $state(0);
	let last = $state.raw(undefined);
	let list = $state.raw([1, 'a', true]);
	let none = $state(undefined);
	let make = (_) => {
		(count = (count + 1));
		return [1, 2, 3];
	};
	let next = (_) => {
		return (count = (count + 1));
	};
	let sum = (x) => {
		const y = (x + count);
		(last = y);
		return y;
	};
	let init = ('i' + (count + 1));
	next();
	count = ((count + 4) * 2);
</script>

<p title={count} lang={last}>{init} {count} {next()}</p>
<p>{next()} {sum(100)} {last} {list[1]}</p>
{#if (next() < 14)}<p>{count} {next()}</p>
{:else}<p>{sum(0)}</p>
{/if}
{#if (list.length === 0)}<p>{next()}</p>
{:else}<p>{next()}&lt;{'&<"'}</p>
{/if}
{#each list as item}<p>{item} {next()} {count}</p>
{:else}<p>{next()}</p>
{/each}
{#each none as item}<p>{next()}</p>
{:else}<p>none {next()}</p>
{/each}
{#each make() as item}{#if (item < 2)}<p>{sum(item)}</p>
{:else}<p>{last}</p>
{/if}
{/each}
<p>{count}</p>
