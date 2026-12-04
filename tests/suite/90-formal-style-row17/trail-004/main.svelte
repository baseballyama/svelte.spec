<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<i>t</i><Child><section class="c">t</section><p class="c" slot="x">t</p></Child><i class="c">t</i><Child>{#if on}{#if on}t{:else}<section class="a">t</section>{/if}<div class="a"><span>t</span>tt</div>{/if}<p class="a" slot="x">t</p>{#each [] as _}<div>t</div>{#each [] as _}<div>t</div><span class="a">t</span>{/each}{/each}</Child><i class="probe"></i>

<style>
	.a > :root {
		border-top-style: dotted;
	}
	b ~ :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
