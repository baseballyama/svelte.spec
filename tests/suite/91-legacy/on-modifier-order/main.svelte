<div on:click|preventDefault|self={(e) => console.log('handler')} on:click={(e) => console.log(e.defaultPrevented)}>
	<button>x</button>
</div>
