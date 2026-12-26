<button
	on:click={() => console.log('a')}
	on:click|capture={() => console.log('capture a')}
	on:click={() => console.log('b')}
	on:click|capture={() => console.log('capture b')}
>x</button>
