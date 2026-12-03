<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if off}{#each [1] as _}<section class="c">t</section>{:else}<p class="a">t</p>{/each}{/if}{#each [] as _}<em class="c b"><em id="y">t</em><em class="a">t</em><b class="a c">t</b></em>{#if on}<span class="a b">t</span><b id="x">t</b>{/if}{/each}<div class="c"><em class="a">t</em>{#if off}<div id="x">t</div>{:else}<p class="c">t</p><div class="c">t</div>{/if}</div><i class="probe"></i>

<style>
	.b .a {
		border-top-style: dotted;
		&#x {
			border-right-style: dotted;
		}
		.a {
			border-bottom-style: dotted;
		}
	}
	section {
		border-left-style: dotted;
		.a {
			float: left;
		}
		&#y {
			clear: both;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
