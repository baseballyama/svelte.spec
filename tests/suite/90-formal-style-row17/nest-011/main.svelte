<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#each [1] as _}<div>t<p>t</p>t</div>{#if on}t<i class="a">t</i>{:else}<div>t</div>t{/if}{/each}<section class="c">{#each [1,2] as _}<div>t</div>t{/each}<section class="a"><section>t</section>t</section></section>{#each [] as _}{#if off}<section class="a">t</section>{/if}{#if off}t<i>t</i>{/if}{/each}<i slot="x">t</i></Child>{#if on}<span>t</span>{#if on}<div class="c">ttt</div>{/if}{:else}<div>t</div><p>t</p>{/if}<span class="a">t</span><i class="probe"></i>

<style>
	section {
		i {
			border-top-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
