<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}<em class="a" class:b={off}><em>t</em><span>t</span><span>t</span></em>{#each [1,2] as _}<span>t</span>{:else}<b class={on ? 'a' : 'b'}>t</b>{/each}{/key}<b><span class="a"><em class="b" class:b={on}>t</em><b>t</b></span><span class={off ? 'c' : 'a'} class:a={on} id="y">t</span></b><i class="probe"></i>

<style>
	#y b#x, p .a {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
