<script>
	const yes = Date.now() > 0;
</script>

{#each [1, 2] as _}<p>{#if yes}<b class="a">x</b>{:else}<b>x</b>{/if}</p><u>x</u>{/each}
<i><u class="probe">x</u></i>

<style>
	p > .a { border-top-style: dotted; }
	u + p { border-right-style: dotted; }
	.probe { outline-style: dotted; }
</style>
