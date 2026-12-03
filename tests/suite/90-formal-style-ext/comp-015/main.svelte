<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p>t</p><p class="a">t</p><div class="a"><section class="b">t</section><section class="b">{#each [1] as _}t{:else}<section>t</section>{/each}<b>t</b></section><Child><div class="b">t</div>{#key on}t<span class="b">t</span>{/key}</Child></div><section class="b">t</section><i class="probe"></i>

<style>
	.b + section {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
