<script>
	let on = $state(true);
	let off = $state(false);
</script>

<section class="a"><i>t</i><div><x-el><div slot="x">t</div><p>t</p></x-el></div></section><x-el><p>t</p>{#if off}<span slot="x">t</span>{#each [] as _}t{:else}<i class="a" slot="y">t</i>{/each}{/if}{#if off}<i>t</i>{:else}<span>t</span><p class="b" slot="x">t</p>{/if}</x-el><i class="probe"></i>

<style>
	p + span + .b {
		border-top-style: dotted;
	}
	div + .a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
