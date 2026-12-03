<script>
	let on = $state(true);
	let off = $state(false);
</script>

<em class={off ? 'c' : 'a'} class:c={on}>t</em><i class="probe"></i>

<style>
	section.b + em#y, p#x + #y {
		border-top-style: dotted;
	}
	b .a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
