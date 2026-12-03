<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><p>t</p>{#if off}{#each [1,2] as _}<div>t</div>{@html "<em></em>"}{/each}{:else}{#each [] as _}<p class="a">t</p>{@html "<em></em>"}{:else}<span>t</span>{/each}{/if}</Child>{#if on}<div class="b">t</div>{:else}{#each [1] as _}<p class="b">t</p>{/each}<div class="b"><div class="a">{@html "<em></em>"}{@html "<em></em>"}<section>t</section></div></div>{/if}<i class="probe"></i>

<style>
	span .b p {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
