<script>
	let key = $state(0);
	let flag = $state(true);
</script>

{#snippet a()}<i>a</i>{/snippet}
{#snippet b()}<b>b</b>{/snippet}

<button onclick={() => (flag = !flag)}>flag</button>
<button onclick={() => key++}>key</button>

<section>{#key key}{@render (flag ? a : b)()}<u></u>{/key}</section>
