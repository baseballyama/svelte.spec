<script>
	const yes = Date.now() > 0;
</script>

<div>{#each [1, 2] as _}<b>x</b><i>x</i>{/each}</div>
<q><p>x</p>{#each [1, 2] as _}{#if yes}<u>x</u>{/if}{/each}<s>x</s></q>
<h1 class="probe">x</h1>

<style>
	i + b { border-top-style: dotted; }
	b ~ b { border-right-style: dotted; }
	u + u { border-bottom-style: dotted; }
	p + s { border-left-style: dotted; }
	u + s { float: left; }
	b + b { clear: both; }
	s ~ u { position: relative; }
	.probe { outline-style: dotted; }
</style>
