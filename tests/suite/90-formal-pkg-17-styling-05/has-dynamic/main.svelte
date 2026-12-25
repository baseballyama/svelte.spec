<script>
	const yes = Date.now() > 0;
</script>

<p>{#if yes}<b class="a">x</b>{:else}<b class="c">x</b>{/if}</p>
{#each [1, 2] as _}<q>x</q><u>x</u>{/each}
<i><u class="probe">x</u></i>

<style>
	p:has(.a) { border-top-style: dotted; }
	p:has(.c) { border-right-style: dotted; }
	u:has(+ q) { border-bottom-style: dotted; }
	p:has(.a.c) { border-left-style: dotted; }
	p:has(.a + .c) { float: left; }
	u:has(+ u) { clear: both; }
	.probe { outline-style: dotted; }
</style>
