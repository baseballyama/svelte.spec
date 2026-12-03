<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [] as _}<em class={on ? 'b' : 'a'}>t</em>{/each}<em class={on ? 'b' : 'a'}><span class={on ? 'c' : 'b'} class:c={off}><b class={off ? 'c' : 'a'}>t</b><em class="c" id="x">t</em><b class="a" class:c={off}>t</b></span>{#key on}<b class={on ? 'a' : 'b'}>t</b>{/key}</em>{#each [] as _}{#key on}<p>t</p>{/key}<b>t</b>{/each}<i class="probe"></i>

<style>
	.c + p, span + * {
		border-top-style: dotted;
	}
	.c {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
