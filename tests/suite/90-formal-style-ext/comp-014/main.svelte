<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

t{#if off}<div class="b"><section class="a">t</section><Child><section>t</section><div>t</div>t</Child></div>{#if on}<span class="b">t</span><section>ttt</section>{:else}<div class="a">t</div>{/if}{:else}{#each [] as _}<p>t</p><span>t</span>{:else}<b class="b">t</b>{/each}{#each [1] as _}<section>t</section><b>t</b>{:else}<span>t</span>{/each}{/if}<i class="probe"></i>

<style>
	b + section + b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
