<script>
	let show = $state(true);
	let flag = $state(true);
</script>

{#snippet a()}<i>a</i>{/snippet}
{#snippet b()}<b>b</b>{/snippet}

<button onclick={() => (flag = !flag)}>flag</button>
<button onclick={() => (show = !show)}>show</button>

<section>{#if show}{@render (flag ? a : b)()}{/if}</section>
<section>{#if show}{@render (flag ? a : null)?.()}<u></u>{/if}</section>
