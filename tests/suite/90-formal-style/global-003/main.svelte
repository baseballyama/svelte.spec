<script>
	let on = $state(true);
	let off = $state(false);
</script>

<em class="a c" id="y"><b class="b"><em>t</em><span id="y">t</span><span>t</span></b></em><div>t</div><i class="probe"></i>

<style>
	:global(.b) .a {
		border-top-style: dotted;
	}
	:global(.b) .c em.b {
		border-right-style: dotted;
	}
	:global(.c) .c ~ div.b, :global(.c) .c > b.b {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
