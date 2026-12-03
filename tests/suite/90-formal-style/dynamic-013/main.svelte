<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}<div class="a">t</div><p class={off ? 'c' : 'a'} class:b={on}><em class={off ? 'c' : 'a'}>t</em><b>t</b></p>{:else}{#each [1,2] as _}<b class:a={on}>t</b><em class="c" class:c={off}>t</em>{:else}<span>t</span>{/each}{/if}{#key on}{#if on}<section class="a">t</section><div>t</div>{:else}<em class="c">t</em><em class="c a" class:a={off}>t</em>{/if}{/key}<i class="probe"></i>

<style>
	#y {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
