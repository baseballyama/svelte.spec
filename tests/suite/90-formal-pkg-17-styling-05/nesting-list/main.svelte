<p><b>x</b></p>
<q><i>x</i></q>
<i><u class="probe">x</u></i>

<style>
	p, q {
		b { border-top-style: dotted; }
		i { border-right-style: dotted; }
		@media all {
			& > b, & > u { border-bottom-style: dotted; }
			p { border-left-style: dotted; }
		}
		&:is(.zz) { float: left; }
	}
	.probe { outline-style: dotted; }
</style>
