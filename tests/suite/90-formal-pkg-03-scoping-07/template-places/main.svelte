<script>
	import Child from './Child.svelte';
	import Other from './Other.svelte';
	let n = $state(0);
	let title = $state('t0');
	let color = $state('red');
	let active = $state(false);
	let Dynamic = $state(Child);
	let list = $state(['a']);
	const next = () => {
		n += 1;
		title = 't' + n;
		color = color === 'red' ? 'blue' : 'red';
		active = active === false;
		Dynamic = active ? Other : Child;
		list = n === 1 ? ['b', 'c'] : [];
	};
</script>

<button onclick={next}>{n}</button>
<p {title} class="base" class:active style:color lang="{title}-{n}">{n === 1 ? title : n}</p>
{#if n === 0}<i>zero</i>{:else if n === 1}<i>one</i>{:else}<i>more</i>{/if}
{#each list as item, i}<u>{item}{i}{n}</u>{:else}<u>none {n}</u>{/each}
{#key n}<s>{title}</s>{/key}
{#await n then value}<em>{value}{title}</em>{/await}
{#snippet show(v)}<q>{v}{n}</q>{/snippet}
{@render show(title)}
<Dynamic />
