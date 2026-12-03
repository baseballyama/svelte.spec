<script>
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span><span class={on ? 'c' : 'a'} id="y">t</span><i class="probe"></i>

<style>
	b, #y em {
		border-top-style: dotted;
	}
	b + span {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
