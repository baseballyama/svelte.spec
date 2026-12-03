<script>
	let u = $state(false);
</script>

<p title={(u && 'x') || 'y'}>t</p><i class="probe"></i>

<style>
	p[title="0"] {
		border-top-style: dotted;
	}
	p[title="false"] {
		border-right-style: dotted;
	}
	p[title="NaN"] {
		border-bottom-style: dotted;
	}
	p[title="y"] {
		border-left-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
