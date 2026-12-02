<div on:click|preventDefault|self={() => console.log('handler')} on:click={(e) => console.log(e.defaultPrevented)}>
	<button>x</button>
</div>
