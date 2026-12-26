<script>
	const yes = Date.now() > 0;
</script>

{#snippet s()}<i>x</i>{/snippet}
{#snippet t()}<u>x</u>{/snippet}
<div><b>x</b>{@render (yes ? s : null)?.()}</div>
<h1 class="probe">x</h1>

<style>
	div i { border-top-style: dotted; }
	div > u { border-right-style: dotted; }
	b + i { border-bottom-style: dotted; }
	b ~ u { border-left-style: dotted; }
	i + u { float: left; }
	i + b { clear: both; }
	.probe { outline-style: dotted; }
</style>
