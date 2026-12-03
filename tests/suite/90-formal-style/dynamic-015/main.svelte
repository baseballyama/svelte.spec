<script>
	let on = $state(true);
	let off = $state(false);
</script>

<span class={on ? 'c' : 'a'} class:a={on}>t</span><em>{#each [] as _}<span class="c" id="x">t</span><b class="c">t</b>{:else}<span class="b" class:b={off}>t</span>{/each}<b>t</b></em><i class="probe"></i>

<style>
	.a + #x, * {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
