<script>
	const yes = Date.now() > 0;
</script>

<div><p>x</p>{#if yes}<b>x</b>{/if}<i>x</i></div>
<q><p>x</p>{#if yes}<u>x</u>{:else}<s>x</s>{/if}<kbd>x</kbd></q>
<h1 class="probe">x</h1>

<style>
	p + b { border-top-style: dotted; }
	p + i { border-right-style: dotted; }
	b + i { border-bottom-style: dotted; }
	p ~ i { border-left-style: dotted; }
	s + kbd { float: left; }
	p ~ kbd { clear: both; }
	p + kbd { position: relative; }
	u + s { table-layout: fixed; }
	i ~ b { vertical-align: top; }
	.probe { outline-style: dotted; }
</style>
