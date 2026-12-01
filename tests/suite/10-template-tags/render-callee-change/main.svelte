<script>
	let flag = $state(true);
	let n = $state(0);
</script>

{#snippet a()}<p>a</p>{/snippet}
{#snippet b()}<p>b</p>{/snippet}

<button onclick={() => (flag = !flag)}>toggle</button>
<button onclick={() => n++}>same</button>
{@render (flag || n < 0 ? a : b)()}
