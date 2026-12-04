<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><p class="c" slot="x">t</p>{#each [1,2] as _}<div class="a"><span class="c">t</span><span class="c">t</span><div>t</div></div><div>t</div>{/each}{#if off}{#each [] as _}tt{/each}{#if on}t{:else}tt{/if}{:else}<div>t</div>{#each [1,2] as _}<section>t</section>{/each}{/if}<span>t</span></Child><p class="a">t</p><i class="probe"></i>

<style>
	.a > span > :root {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
