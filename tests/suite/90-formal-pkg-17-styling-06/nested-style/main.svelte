<script>
	const yes = Date.now() > 0;
</script>

<div><style class="a">em { top: 0 }</style><p>x</p></div>
{#if yes}<q><style>em { top: 0 }</style></q>{/if}
<h1 class="probe">x</h1>

<style>
	style { border-top-style: dotted; }
	div > style.a { border-right-style: dotted; }
	style + p { border-bottom-style: dotted; }
	q > .a { border-left-style: dotted; }
	style p { float: left; }
	.probe { outline-style: dotted; }
</style>
