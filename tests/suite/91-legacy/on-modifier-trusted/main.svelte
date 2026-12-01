<button on:click|trusted={() => console.log('trusted')} on:click={(e) => console.log(e.isTrusted)}>x</button>
