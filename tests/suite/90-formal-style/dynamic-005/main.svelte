<script>
	let on = $state(true);
	let off = $state(false);
</script>

<div class="a"><p class="a c">t</p>{#each [1] as _}<b class={off ? 'a' : 'c'}>t</b><section class={off ? 'c' : 'a'}>t</section>{:else}<span class={on ? 'c' : 'b'}>t</span>{/each}{#each [1,2] as _}<em>t</em><section>t</section>{/each}</div><p><em class={off ? 'b' : 'a'}>t</em>{#each [] as _}<b class="b">t</b>{:else}<em class="c" class:b={on}>t</em>{/each}</p><i class="probe"></i>

<style>
	*.c #x, p em.b {
		border-top-style: dotted;
	}
	.a {
		border-right-style: dotted;
	}
	div#y em.a, p div.a {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
